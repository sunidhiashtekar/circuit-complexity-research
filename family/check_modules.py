"""Kernel-check each large first-gate case in a fresh process to bound peak memory."""
import argparse
import os
import json
from pathlib import Path
import re
import subprocess
import zipfile
from tempfile import TemporaryDirectory
from frontier_certificate import generate
from free_certificate import generate as generate_free, INTERVAL_ROOTS


SOURCE = Path(__file__).resolve().parent
LIMITS = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 64000 in\n'
CORE = 'PEqualNP.Outside.V_meta_113027__k11'
SLICE = re.compile(re.escape(LIMITS) +
                   r'(?:private )?theorem (\w+) : (CoreSearch\.replaySlice [^\n]+?) := by decide \+kernel')


def verify(directory, interval_only=False, transfer=None, headline=False):
    env = dict(os.environ, LEAN_PATH=str(directory) + os.pathsep + os.environ['LEAN_PATH'])

    def build(module, source, verify_axioms=()):
        path = directory.joinpath(*module.split('.')).with_suffix('.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        result = subprocess.run(
            ['lean', '-j1', '-R', str(directory), '-o', str(path.with_suffix('.olean')), str(path)],
            env=env, check=True, stdout=subprocess.PIPE if verify_axioms else None, text=True)
        for name in verify_axioms:
            if f"'{name}' does not depend on any axioms" in result.stdout.splitlines():
                continue
            match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", result.stdout)
            if not match or not {a.strip() for a in match[1].split(',')} <= {
                    'propext', 'Classical.choice', 'Quot.sound'}:
                raise RuntimeError(f'Unexpected axiom report for {name}: {result.stdout}')
        if verify_axioms:
            print(result.stdout, end='', flush=True)

    def checked_family(source):
        imports = []
        def separate(match):
            name, claim = match.groups()
            module = 'CheckedSlice' + str(len(imports))
            build(module, f'import {CORE}\nopen {CORE}\nnamespace {module}\n'
                  f'{LIMITS}theorem checked : {claim} := by decide +kernel\nend {module}\n')
            imports.append('import ' + module)
            # The assembled file still checks the exact original proposition at every use.
            return f'private theorem {name} : {claim} := {module}.checked'
        body = SLICE.sub(separate, source)
        return '\n'.join(imports) + '\n' + body

    if interval_only or transfer or headline:
        if transfer:
            names = ('ThresholdFour', 'ParityThree', 'CycleFive')
            targets = {name: (f'{name}.binary_lower', f'{name}.cost') for name in names}
            generated = {path.stem: path for path in transfer.glob('*.lean')}
            if 'TransferExamples' in generated:
                targets['TransferExamples'] = ('TransferExamples.threshold_sharp',
                                               'TransferExamples.cycle_sharp',
                                               'TransferExamples.parity_binary_sharp')
            standalone = {
                'ThreeRows': ('at_most_one_binary',),
                'CycleFour': ('binary_lower', 'cost'),
                'CycleFourGreedy': ('same_exclusion', 'every_deletion'),
                'CyclePacking': ('small_completion', 'exact_row_count'),
                'ThresholdBoundary': ('characterization',),
                'PartialExtension': ('adds_row',),
                'BipartiteRows': ('seven_lower', 'complete_attains', 'every_deletion'),
                'ParitySixRows': ('lower_on_six', 'every_six'),
            }
            targets.update((module, tuple(f'{module}.{name}' for name in names))
                           for module, names in standalone.items() if module in generated)
        elif headline:
            targets = {'IntervalHeadline': ('IntervalHeadline.count',
                                             'IntervalHeadline.binary_lower', 'IntervalHeadline.sharp')}
            generated = {module: directory / (module + '.lean')
                         for module in generate_free('WholeInterval', INTERVAL_ROOTS, 7, directory, bucket_size=48)}
        else:
            targets = {
                'IntervalCount': ('IntervalCount.count',),
                'WholeInterval': ('WholeInterval.binary_lower', 'WholeInterval.cost', 'WholeInterval.optimum'),
                'CompleteProfile': ('CompleteProfile.exact_all',),
            }
            generated = {module: directory / (module + '.lean')
                         for module in generate_free('WholeInterval', INTERVAL_ROOTS, 7, directory)}
            for mask, budget in ((6, 9), (7, 9), (12, 10), (14, 10), (13, 10), (4, 11)):
                _, _, _, modules = generate(mask, budget, directory, 24)
                generated.update((module, directory / (module + '.lean')) for module in modules)

        checked = set()

        def replay(module):
            if module in checked or '.' in module or module == 'Mathlib':
                return
            path = generated.get(module, SOURCE / (module + '.lean'))
            source = path.read_text()
            for dependency in re.findall(r'(?m)^import ([\w.]+)\s*$', source):
                replay(dependency)
            if module == 'ElevenGateFamily':
                source = checked_family(source)
            axioms = targets.get(module, ())
            source += ''.join(f'\n#print axioms {name}\n' for name in axioms)
            build(module, source, axioms)
            checked.add(module)
            print('Checked', module, flush=True)

        for module in targets:
            replay(module)
        return

    for module in ('CircuitDuality', 'ElevenGateFamily', 'DualFamily', 'Collision',
                   'MonotoneReplay', 'FrontierCertificate', 'CompactFrontier', 'ExtraFrontier'):
        source = (SOURCE / (module + '.lean')).read_text()
        if module == 'ElevenGateFamily':
            source = checked_family(source)
        strict_lemmas = {
            'MonotoneReplay': ('MonotoneReplay.circuit_build_strict',),
            'FrontierCertificate': ('MonotoneReplay.Frontier.exclude_circuit_strict',),
        }.get(module, ())
        source += ''.join(f'\n#print axioms {lemma}\n' for lemma in strict_lemmas)
        build(module, source, strict_lemmas)
        print('Checked', module, flush=True)

    build('OneWireDecomposition', (SOURCE / 'OneWireDecomposition.lean').read_text(),
          tuple('OneWireDecomposition.' + name for name in
                ('factors_iff_twoRows', 'oneShared_exact', 'endpoints', 'twoShared_all')))

    build('EndpointPartitions', (SOURCE / 'EndpointPartitions.lean').read_text(),
          ('EndpointPartitions.no_disjoint',))
    build('SharedPinChoice', (SOURCE / 'SharedPinChoice.lean').read_text(),
          ('SharedPinChoice.denotes', 'SharedPinChoice.one_shared_suffices',
           'SharedPinChoice.no_uniform_choice'))
    build('EssentialLayouts', (SOURCE / 'EssentialLayouts.lean').read_text(),
          tuple('EssentialLayouts.' + name for name in
                ('essential_iff', 'no_disjoint_pair', 'one_suffices', 'one_impossible', 'two_suffice')))

    wiring = ('rewire_ops', 'injective_budget', 'injective_exact', 'collapsed_upper', 'eleven_embedded', 'identification_loses_exactness')
    build('InputWiring', (SOURCE / 'InputWiring.lean').read_text(),
          tuple('InputWiring.' + name for name in wiring))
    print('Checked InputWiring', flush=True)

    build('BinaryCost', (SOURCE / 'BinaryCost.lean').read_text())
    build('FreshGate', (SOURCE / 'FreshGate.lean').read_text(),
          ('FreshGate.split_lower', 'FreshGate.split_upper', 'FreshGate.split_exact',
           'FreshGate.ignored_pin', 'FreshGate.reused_pin'))
    build('PhysicalRestriction', (SOURCE / 'PhysicalRestriction.lean').read_text())
    build('MatrixRestriction', (SOURCE / 'MatrixRestriction.lean').read_text(),
          ('MatrixRestriction.ordered', 'MatrixRestriction.pair_lift', 'MatrixRestriction.from_table'))
    build('MatrixReadsBack', (SOURCE / 'MatrixReadsBack.lean').read_text(), ('MatrixReadsBack.lower',))
    build('SmallPhysical', (SOURCE / 'SmallPhysical.lean').read_text(), ('SmallPhysical.lower',))
    build('CopiedSelector', (SOURCE / 'CopiedSelector.lean').read_text(), ('CopiedSelector.exact_one_not',))
    growth = ('exact_extension', 'exact_iteration', 'exact_extension_iff', 'exact_growth',
              'original_growth', 'exact_growth_iff', 'mask_four_alternatives', 'projection_extensions', 'negation_extensions', 'ignored_counterexample')
    build('FreshInputExact', (SOURCE / 'FreshInputExact.lean').read_text(),
          tuple('FreshInputExact.' + name for name in growth))
    build('FreshOutput', (SOURCE / 'FreshOutput.lean').read_text(), ('FreshOutput.exact_iff',))
    build('PolarityBounds', (SOURCE / 'PolarityBounds.lean').read_text(),
          tuple('PolarityBounds.' + key for key in ('input_step','output_step','twice','between')))
    build('SignedBinaryFloor', (SOURCE / 'SignedBinaryFloor.lean').read_text(),
          ('SignedBinaryFloor.inputs_iff','SignedBinaryFloor.output_iff','SignedBinaryFloor.ignored_example','SignedBinaryFloor.rewire'))

    build('GraphVertexCopy', (SOURCE / 'GraphVertexCopy.lean').read_text(),
          ('GraphVertexCopy.exact_duplicate_iff', 'GraphVertexCopy.isolated_exact_iff'))
    build('BudgetSplit', (SOURCE / 'BudgetSplit.lean').read_text(),
          ('BudgetSplit.extension_iff', 'BudgetSplit.no_saving_iff'))
    build('OneNotGraph', (SOURCE / 'OneNotGraph.lean').read_text(),
          ('OneNotGraph.posted_iff', 'OneNotGraph.duplicate_iff'))
    build('GraphAttachment', (SOURCE / 'GraphAttachment.lean').read_text(),
          ('GraphAttachment.restrict_attach', 'GraphAttachment.positive_lower'))
    build('HullWeight', (SOURCE / 'HullWeight.lean').read_text(), ('HullWeight.membership_iff',))
    build('HullComplement', (SOURCE / 'HullComplement.lean').read_text(), ('HullComplement.weights',))
    build('MonotoneEvaluation', (SOURCE / 'MonotoneEvaluation.lean').read_text(), ('MonotoneEvaluation.computes',))
    build('HullPrimeGap', (SOURCE / 'HullPrimeGap.lean').read_text(),
          ('HullPrimeGap.all_moduli', 'HullPrimeGap.five'))
    historical = 'V_meta_112966__k11'
    build('Archived112966',
          (SOURCE.parent / 'research-proofs' / (historical + '.lean')).read_text())
    build('Contract112966', (SOURCE / 'Contract112966.lean').read_text(), ('Contract112966.exact_ten', 'Contract112966.exact_variants'))
    for module in ('Split110908', 'Split110246', 'Split109744'):
        build(module, (SOURCE / (module + '.lean')).read_text(),
              (module + '.twelve_extensions', module + '.archived_table'))
    build('InteriorSplits', (SOURCE / 'InteriorSplits.lean').read_text(),
          ('InteriorSplits.one_split', 'InteriorSplits.two_splits'))
    print('Checked fresh-input constructions and lower bounds', flush=True)

    for mask, budget in ((6, 9), (7, 9), (12, 10), (14, 10), (13, 10), (4, 11)):
        _, _, _, modules = generate(mask, budget, directory, 24)
        for module in modules:
            path = directory / (module + '.lean')
            expected = (f'{module}.no_monotone',) if module.endswith('Proof') else ()
            build(module, path.read_text(), expected)
        print(f'Checked exclusion of {budget} gates for F({mask})', flush=True)
    build('FrontierFamily', (SOURCE / 'FrontierFamily.lean').read_text(),
          ('ElevenGateFamily.exact_ten_masks', 'ElevenGateFamily.exact_ten_duals',
           'ElevenGateFamily.certified_profile', 'ElevenGateFamily.exact_eleven_of_exclusion',
           'ElevenGateFamily.exact_twelve_of_exclusion'))
    print('Checked FrontierFamily', flush=True)
    for mask in (12, 14, 13, 4):
        module = f'Mask{mask}Exact'
        build(module, (SOURCE / (module + '.lean')).read_text(),
              (module + '.exact_original', module + '.exact_dual'))
        print('Checked', module, flush=True)

    build('CompleteProfile', (SOURCE / 'CompleteProfile.lean').read_text(),
          ('CompleteProfile.exact_all','CompleteProfile.exact_duals','CompleteProfile.split_profile'))
    build('IntervalChoices', (SOURCE / 'IntervalChoices.lean').read_text())
    build('IntervalCount', (SOURCE / 'IntervalCount.lean').read_text(), ('IntervalCount.count',))
    # Maximal false rows of the upper endpoint and minimal true rows of the lower one.
    selected = ((31, 47, 51, 71, 81, 98), (56, 84, 90, 100, 105, 106, 112))
    _, _, _, modules = generate(0, 7, directory, 24, selected=selected)
    for module in modules[:-1]:
        build(module, (directory / (module + '.lean')).read_text())
    build('IntervalPhysical', (SOURCE / 'IntervalPhysical.lean').read_text(),
          ('IntervalPhysical.binary_floor', 'IntervalPhysical.physical_floor', 'IntervalPhysical.attained'))
    build('AffineSplit', (SOURCE / 'AffineSplit.lean').read_text(), ('AffineSplit.corner',))
    build('MonotoneCount', (SOURCE / 'MonotoneCount.lean').read_text(),
          ('MonotoneCount.monotone_count', 'MonotoneCount.nonmonotone_count'))
    build('IntervalFive', (SOURCE / 'IntervalFive.lean').read_text(),
          ('IntervalFive.classify', 'IntervalFive.ignores', 'IntervalFive.in_interval', 'IntervalFive.sharp_four'))
    build('IntervalNine', (SOURCE / 'IntervalNine.lean').read_text(), ('IntervalNine.exact_nine',))
    build('IntervalMonotone', (SOURCE / 'IntervalMonotone.lean').read_text(),
          ('IntervalMonotone.monotone_iff', 'IntervalMonotone.coefficients'))
    build('FreeFrontier', (SOURCE / 'FreeFrontier.lean').read_text(), ('FreeFrontier.lower',))
    build('FirstGateProjection', (SOURCE / 'FirstGateProjection.lean').read_text(),
          ('FirstGateProjection.after_gate', 'FirstGateProjection.by_first'))
    build('RowSeparation', (SOURCE / 'RowSeparation.lean').read_text(), ('RowSeparation.prune_sound',))
    build('TerminalGate', (SOURCE / 'TerminalGate.lean').read_text(), ('TerminalGate.reject_sound',))
    for module in generate_free('WholeInterval', INTERVAL_ROOTS, 7, directory):
        build(module, (directory / (module + '.lean')).read_text())
    build('WholeInterval', (SOURCE / 'WholeInterval.lean').read_text(),
          ('WholeInterval.binary_lower', 'WholeInterval.cost', 'WholeInterval.optimum'))
    spec = json.loads((SOURCE / 'five-ten-certificate.json').read_text())
    for module in generate_free('TenFree', spec['free_roots'], 8, directory):
        build(module, (directory / (module + '.lean')).read_text())
    _, _, _, modules = generate(0, 9, directory, 24, custom=spec)
    for module in modules:
        build(module, (directory / (module + '.lean')).read_text())
    build('IntervalTen', (SOURCE / 'IntervalTen.lean').read_text(), ('IntervalTen.exact_ten', 'IntervalTen.monotone_profile'))
    for spec in json.loads((SOURCE / 'floor-pin-certificates.json').read_text()):
        _, _, _, modules = generate(0, 7, directory, 24, custom=spec)
        for module in modules:
            build(module, (directory / (module + '.lean')).read_text())
    build('IntervalFloor', (SOURCE / 'IntervalFloor.lean').read_text(),
          ('IntervalFloor.ignores_at_eight', 'IntervalFloor.eight_iff'))
    build('IntervalNineCases', (SOURCE / 'IntervalNineCases.lean').read_text(),
          ('IntervalNineCases.exact', 'IntervalNineCases.distinct'))
    build('SignedFive', (SOURCE / 'SignedFive.lean').read_text(), ('SignedFive.upper', 'SignedFive.exact_of_binary'))
    signed = json.loads((SOURCE / 'five-signed-certificate.json').read_text())
    for module in generate_free('SignedFive', signed['roots'], 8, directory):
        build(module, (directory / (module + '.lean')).read_text())
    build('FiveProfile', (SOURCE / 'FiveProfile.lean').read_text(),
          ('FiveProfile.exact_nonmonotone', 'FiveProfile.formula', 'FiveProfile.all_ignoring'))

    for spec in json.loads((SOURCE / 'strong-floor-certificates.json').read_text()):
        for module in generate_free(spec['prefix'], spec['roots'], spec['budget'], directory):
            build(module, (directory / (module + '.lean')).read_text())
    build('RestrictedBinary', (SOURCE / 'RestrictedBinary.lean').read_text(),
          ('BinaryFloor.pin0', 'BinaryFloor.pin1'))
    build('BinaryFloor', (SOURCE / 'BinaryFloor.lean').read_text(),
          ('BinaryFloor.remaining', 'BinaryFloor.remaining_cost', 'BinaryFloor.nonmonotone_cost'))
    build('TwoDrops', (SOURCE / 'TwoDrops.lean').read_text(),
          ('TwoDrops.two_negations', 'TwoDrops.eleven'))
    build('SignedEndpoints', (SOURCE / 'SignedEndpoints.lean').read_text(),
          ('SignedEndpoints.flip_exact','SignedEndpoints.exact','SignedEndpoints.count'))
    build('SignedPairs', (SOURCE / 'SignedPairs.lean').read_text(),
          ('SignedPairs.exact','SignedPairs.count','SignedPairs.twelve_lower'))
    build('SignedPairBoundary', (SOURCE / 'SignedPairBoundary.lean').read_text(), ('SignedPairBoundary.drops_iff',))
    build('SingleNotPairs', (SOURCE / 'SingleNotPairs.lean').read_text(),
          ('SingleNotPairs.possible_iff','SingleNotPairs.construct'))
    build('ChainNegations', (SOURCE / 'ChainNegations.lean').read_text(), ('ChainNegations.lower',))
    build('SignedFourDrops', (SOURCE / 'SignedFourDrops.lean').read_text(),
          ('SignedFourDrops.range','SignedFourDrops.count'))
    build('NearFullSigns', (SOURCE / 'NearFullSigns.lean').read_text(), ('NearFullSigns.six','NearFullSigns.seven'))
    build('SignedPairWitnesses', (SOURCE / 'SignedPairWitnesses.lean').read_text(),
          ('SignedPairWitnesses.bottom01',))

    build('DropPattern', (SOURCE / 'DropPattern.lean').read_text(), ('DropPattern.pattern',))
    build('DropCount', (SOURCE / 'DropCount.lean').read_text(), ('DropCount.count',))
    spec = json.loads((SOURCE / 'drop-face-certificate.json').read_text())
    for module in generate_free(spec['prefix'], spec['roots'], spec['budget'], directory):
        build(module, (directory / (module + '.lean')).read_text())
    build('DropFloor', (SOURCE / 'DropFloor.lean').read_text(), ('DropFloor.lift','DropFloor.binary','DropFloor.twelve'))
    build('ThirteenCases', (SOURCE / 'ThirteenCases.lean').read_text(),
          ('ThirteenCases.signed_face','ThirteenCases.exact0','ThirteenCases.exact1','ThirteenCases.distinct'))
    build('ThirteenFamily', (SOURCE / 'ThirteenFamily.lean').read_text(),
          ('ThirteenFamily.lower','ThirteenFamily.count'))
    build('DropFaces', (SOURCE / 'DropFaces.lean').read_text(), ('DropFaces.lower',))
    build('DropFaceCount', (SOURCE / 'DropFaceCount.lean').read_text(),
          ('DropFaceCount.count','DropFaceCount.every'))
    build('ParityFaces', (SOURCE / 'ParityFaces.lean').read_text(),
          ('ParityFaces.binary','ParityFaces.physical','ParityFaces.count','ParityFaces.upper_zero'))
    build('StrongProfiles', (SOURCE / 'StrongProfiles.lean').read_text(),
          ('StrongProfiles.binary','StrongProfiles.physical','StrongProfiles.count'))
    build('StrongUpper', (SOURCE / 'StrongUpper.lean').read_text(), ('StrongUpper.upper','StrongUpper.range'))
    build('SampledCircuit', (SOURCE / 'SampledCircuit.lean').read_text(),
          ('SampledCircuit.cost', 'SampledCircuit.reject_sound'))
    build('ThreeInputMaximum', (SOURCE / 'ThreeInputMaximum.lean').read_text(), ('ThreeInputMaximum.maximum',))
    build('ThreeInputHard', (SOURCE / 'ThreeInputHard.lean').read_text(), ('ThreeInputHard.seven_lower',))
    build('OneNotGuard', (SOURCE / 'OneNotGuard.lean').read_text(), ('OneNotGuard.guard', 'OneNotGuard.parity'))
    build('GuardInterval', (SOURCE / 'GuardInterval.lean').read_text(),
          ('GuardInterval.guard_iff', 'GuardInterval.representation_iff'))
    build('MonotoneBuild', (SOURCE / 'MonotoneBuild.lean').read_text(), ('MonotoneBuild.one_not_iff',))
    build('SignedOneNot', (SOURCE / 'SignedOneNot.lean').read_text(), ('SignedOneNot.possible', 'SignedOneNot.counts'))
    build('EssentialGateCount', (SOURCE / 'EssentialGateCount.lean').read_text(), ('EssentialGateCount.bound',))
    build('GuardPins', (SOURCE / 'GuardPins.lean').read_text(), ('GuardPins.unavoidable',))
    build('GuardPrefix', (SOURCE / 'GuardPrefix.lean').read_text(), ('GuardPrefix.earliest',))
    build('PairSymmetry', (SOURCE / 'PairSymmetry.lean').read_text(), ('PairSymmetry.same_budget', 'PairSymmetry.open_pair'))
    build('PositiveReplay', (SOURCE / 'PositiveReplay.lean').read_text(), ('PositiveReplay.replay',))
    build('PositiveQuota', (SOURCE / 'PositiveQuota.lean').read_text(), ('PositiveQuota.sound', 'PositiveQuota.skip_sound'))
    build('OddGuardBudget', (SOURCE / 'OddGuardBudget.lean').read_text(), ('OddGuardBudget.lower', 'OddGuardBudget.one_exact', 'OddGuardBudget.optimal_not_count'))
    if os.environ.get('CHECK_PARITY_LRAT') == '1':
        with zipfile.ZipFile(SOURCE / 'three-parity-segments.zip') as certificate:
            for module in ['OddOrigin', *(f'OddPart{i}' for i in range(57)), 'OddParityLower']:
                axioms = ('ThreeOddSegment.lower',) if module == 'OddParityLower' else ()
                build(module, certificate.read(module + '.lean').decode(), axioms)
    build('ThreeInputClassification', (SOURCE / 'ThreeInputClassification.lean').read_text(),
          ('ThreeInputClassification.seven_iff', 'ThreeInputClassification.exact_eight',
           'ThreeInputClassification.count', 'ThreeInputClassification.one_not_iff'))
    build('ThreeInputOneNot', (SOURCE / 'ThreeInputOneNot.lean').read_text(),
          ('ThreeInputOneNot.some_iff', 'ThreeInputOneNot.seven_iff', 'ThreeInputOneNot.counts'))
    for spec in json.loads((SOURCE / 'chain-face-certificates.json').read_text()):
        modules = generate_free(spec['prefix'], spec['roots'], spec['budget'], directory,
                                spec['negative_rows'])
        for module in modules:
            build(module, (directory / (module + '.lean')).read_text())
    build('ChainFaces', (SOURCE / 'ChainFaces.lean').read_text(),
          ('ChainFaces.binary', 'ChainFaces.physical', 'ChainFaces.count', 'ChainFaces.every'))
    build('CentralDropFaces', (SOURCE / 'CentralDropFaces.lean').read_text(),
          ('CentralDropFaces.physical', 'CentralDropFaces.count', 'CentralDropFaces.every'))
    build('SixChainAssembly', (SOURCE / 'SixChainAssembly.lean').read_text(), ('SixChainAssembly.physical',))



if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--interval', action='store_true', help='check the interval preprint’s three headline results')
    modes.add_argument('--headline', action='store_true', help='check the interval size and sharp bound without the 16-value profile')
    modes.add_argument('--transfer', type=Path, help='check generated transfer-study proofs from this directory')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        verify(Path(directory), interval_only=args.interval, transfer=args.transfer, headline=args.headline)
