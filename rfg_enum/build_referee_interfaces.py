"""Prepare isolated referee-revision candidates, never relabel old receipts.

This exposes named claims already proved by the library. Candidates are not
registry-ready until fresh type/kernel/Comparator checks and semantic review.
The extra self-core implementation certificate remains fully proved support,
under the referee's stated alternative; no count-only registry placeholder.
"""
from pathlib import Path
import hashlib
import json
import re
import sys
from rfg_enum.build_referee_series import series_contract, series_native
from rfg_enum.readable_arithmetic import DETERMINED, determined_records, readable_theorems

FORMAL = Path(__file__).resolve().parent/'formal'
GS = FORMAL/'development/grouped_statement'
OUT = FORMAL/'development/referee_revision'
PROFILE_PORTS = {
    'numericCycleProfileSum': ('first second', 'max first.bound second.bound',
        '(fun length => first.multiplicity length + second.multiplicity length)'),
    'numericCycleSelectedProfile': ('profile selected', 'profile.bound',
        '(numericCycleSelectionMultiplicity profile selected)'),
    'numericCycleRemainderProfile': ('profile selected', 'profile.bound',
        '(fun length => profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length)'),
    'numericCycleProfileRemoveUnit': ('profile', 'profile.bound',
        '(removeOrbitInventory profile.multiplicity 1)'),
    'numericCycleProfileQuotient': ('profile period periodPositive', 'profile.bound',
        '(fun length => profile.multiplicity (period * length))'),
    'numericInventoryRemoveCycle': ('profile length positive', 'profile.bound',
        '(removeOrbitInventory profile.multiplicity length)'),
    'cyclePartitionNumericProfile': ('size partition', 'size', 'partition.val'),
}
sys.path.insert(0, str(GS))
from build_let_elections import fields
from prune_proof_slot_helpers import HEAD


def clean(text):
    text = re.sub(r'(?m)^(?:public meta import Lean|import all Lean.Meta.Match.Match)\n', '', text)
    text = re.sub(r'(?m)^run_elab Lean.modifyEnv.*\n', '', text)
    text = re.sub(r'(?m)^attribute \[local instance (?:2000|10)\].*\n', '', text)
    return re.sub(r'\n{3,}', '\n\n', text)


def named(name):
    special = {'massRecurrence_recurrence':'mass_recurrence',
        'terminalStructure_count':'terminal_fan_count',
        'terminalStructure_structureTheorem':'terminal_fan_structure',
        'labeledElections':'labeled_elections',
        'twoRootRecurrence_recurrence':'two_root_recurrence',
        'standard_gamma_block_determinant':'gamma_matrix_tree_determinant'}
    tail = name.removeprefix('claim_')
    return 'publication_'+special.get(tail, re.sub(r'(?<=[a-z0-9])([A-Z])', r'_\1', tail).lower())


def prune_unused(text, roots):
    """Drop unreachable Challenge scaffolding, never native proof-library roots."""
    declarations = {}
    # The arithmetic statement reopens Statement after its base vocabulary.
    # Audit every namespace block, not merely the first occurrence.
    for opening in re.finditer(r'(?m)^namespace (ReducibleFlow\.(?:Formal|Statement))\n', text):
        begin = opening.end()
        finish = text.index('end '+opening[1]+'\n', begin)
        region = text[begin:finish]
        heads = list(HEAD.finditer(region))
        for index, match in enumerate(heads):
            end = heads[index+1].start() if index+1 < len(heads) else len(region)
            command = re.search(r'(?m)^(?:attribute|end|namespace|section|open)\b', region[match.end():end])
            if command:
                end = match.end()+command.start()
            name = opening[1]+'.'+match[1]
            assert name not in declarations, ('Duplicate source declaration',name)
            declarations[name] = (begin+match.start(),begin+end,region[match.start():end])
    tails = {name:name.rsplit('.',1)[-1] for name in declarations}
    def referenced(code):
        tokens = {token.rstrip('.') for token in re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', code)}
        ends = {part for token in tokens for part in token.split('.')}
        return {name for name,tail in tails.items() if name in tokens or tail in ends}
    attributes = '\n'.join(line for line in text.splitlines() if line.startswith('attribute '))
    active = {name for name,tail in tails.items() if tail in roots} | referenced(attributes)
    pending = list(active)
    while pending:
        name = pending.pop()
        for dependency in referenced(declarations[name][2])-active:
            active.add(dependency)
            pending.append(dependency)
    removed = sorted(set(declarations)-active)
    for name in sorted(removed,key=lambda name:declarations[name][0],reverse=True):
        start,end,_ = declarations[name]
        text = text[:start]+text[end:]
    return clean(text), removed


def shared_kernel(text):
    """Use one literal, self-contained graph/reducibility base in each entry.

    This changes only the placement and explicitness of section parameters;
    the subsequent native binder audits and official comparisons must pass.
    No library definition or proof is edited.
    """
    template = clean((GS/'rebalanced_companions/RebalancedStructureChallenge.lean').read_text(encoding='utf-8'))
    common = template[template.index('def Loopless'):template.index('def RootSubsetGraph')]
    names = {'Loopless','Reach','Strong','dropLoop','Survivors','mergeMap','contractRelation','T1T2Collapse'}
    heading = re.compile(r'(?m)^(?:noncomputable )?(?:def|abbrev|inductive)\s+(\w+)\b')
    spans = []
    for match in heading.finditer(text):
        if match[1] not in names:
            continue
        ending = re.search(r'(?m)^(?:(?:noncomputable )?(?:def|abbrev|inductive|structure|class|theorem|instance)\b|end\b|section\b|namespace\b|open\b|attribute\b)', text[match.end():])
        assert ending, match[1]
        spans.append((match.start(),match.end()+ending.start()))
    assert len(spans)==len(names)
    for start,end in reversed(spans):
        text=text[:start]+text[end:]
    position=text.index('\n',text.index('open Classical'))+1
    text=text[:position]+'\n'+common+text[position:]
    return re.sub(r'\n{3,}','\n\n',text)


def write(name, text):
    if name.endswith('Challenge.lean'):
        text=shared_kernel(text)
    path = OUT/name
    path.write_text(text, encoding='utf-8', newline='\n')
    return dict(path=path.relative_to(FORMAL).as_posix(), lines=len(text.splitlines()),
        bytes=len(text.encode()), sha256=hashlib.sha256(text.encode()).hexdigest())


def profile_contracts(root):
    """Expose every computational field, abstracting only validity proofs.

    One named conjunction states the seven complete constructor programs.
    Native-only binding predicates and full function uniqueness are checked
    separately. No graph count or constructor data is left unconstrained.
    """
    clauses, native_bindings = [], []
    common = '''
def ProfileValues (candidate : NumericCycleProfile) (bound : Nat) (multiplicity : Nat → Nat) : Prop :=
  candidate.bound = bound ∧ candidate.multiplicity = multiplicity
'''
    for name,(args,bound,multiplicity) in PROFILE_PORTS.items():
        match = re.search(r'(?ms)^def '+name+r'\b.*?(?=^\S|\Z)',root)
        assert match,name
        signature = match[0].split(' where',1)[0]
        assert signature.endswith(': NumericCycleProfile')
        clauses.append('(∀ '+args+', ProfileValues ('+name+' '+args+')\n    ('+bound+') '+multiplicity+')')
        parameters = signature[len('def '+name):].rsplit(': NumericCycleProfile',1)[0].strip()
        function_type = re.sub(r'\)\s*\(', ') → (',parameters)+' → NumericCycleProfile'
        predicate = 'profile_output_'+name
        prefix = 'profile_'+name
        native_bindings.append('def '+predicate+' (candidate : '+function_type+') : Prop :=\n'
            '  ∀ '+args+', ProfileValues (candidate '+args+') ('+bound+') '+multiplicity+'\n\n'
            'theorem '+prefix+'_native : '+predicate+' '+name+' := by\n'
            '  intro '+args+'\n  exact ⟨rfl, rfl⟩\n\n'
            'theorem '+prefix+'_unique (candidate : '+function_type+')\n'
            '    (specified : '+predicate+' candidate) : candidate = '+name+' := by\n'
            '  funext '+args+'\n  apply profile_values_unique\n'
            '  exact ⟨(specified '+args+').1.trans ('+prefix+'_native '+args+').1.symm,\n'
            '    (specified '+args+').2.trans ('+prefix+'_native '+args+').2.symm⟩\n')
    clauses += ['ProfileValues unitPoolNumericProfile 1 (singletonOrbitInventory 1)',
        '(∀ profile length present index, (numericCycleAnchorSelection profile length present index).val =\n'
        '    if length = index.val then 1 else 0)',
        '(∀ p v, (cycleSuccessor p v).1 = v.1 ∧\n'
        '    (cycleSuccessor p v).2.val = (v.2.val+1)%v.1.1.val)']
    bundle = 'theorem profile_constructors :\n  '+' ∧\n  '.join(clauses)
    challenge = common+'\n'+bundle+' := by sorry\n'
    native = common+'''
theorem profile_values_unique {candidate reference : NumericCycleProfile}
    (same : ProfileValues candidate reference.bound reference.multiplicity) : candidate = reference := by
  cases candidate with
  | mk bound multiplicity zero outside =>
    cases reference with
    | mk referenceBound referenceMultiplicity referenceZero referenceOutside =>
      rcases same with ⟨rfl, rfl⟩
      rfl
'''
    native += '\n'+bundle+' := by\n  refine ⟨'+', '.join('?'+'_' for _ in clauses)+'⟩\n'
    native += ''.join('  · intro '+args+'\n    exact ⟨rfl, rfl⟩\n' for args,_,_ in PROFILE_PORTS.values())
    native += '''  · exact ⟨rfl, rfl⟩
  · intro profile length present index
    dsimp [numericCycleAnchorSelection]
    split <;> rfl
  · intro p v
    exact ⟨rfl, rfl⟩
'''
    native += '\n'+'\n'.join(native_bindings)
    native += '''
def CycleSuccessorOutput (candidate : (p : NumericCycleProfile) → CycleVertices p → CycleVertices p) : Prop :=
  ∀ p v, (candidate p v).1 = v.1 ∧ (candidate p v).2.val = (v.2.val+1)%v.1.1.val

theorem cycle_successor_output_native : CycleSuccessorOutput cycleSuccessor := by
  intro p v
  exact ⟨rfl, rfl⟩

theorem cycle_successor_output_unique
    (candidate : (p : NumericCycleProfile) → CycleVertices p → CycleVertices p)
    (specified : CycleSuccessorOutput candidate) : candidate = cycleSuccessor := by
  funext p v
  rcases v with ⟨index, position⟩
  have law := specified p ⟨index, position⟩
  rcases h : candidate p ⟨index, position⟩ with ⟨other, value⟩
  rw [h] at law
  obtain ⟨rfl, second⟩ := law
  apply congrArg (Sigma.mk other)
  apply Fin.ext
  exact second
'''
    root=root.replace('/-! Independent mathematical interface under development; not a whole-paper release. -/\n','')
    return root.replace('\nend ReducibleFlow.Statement\n',challenge+'\nend ReducibleFlow.Statement\n'),native


def pin_centralizer_instances(text):
    """Explicit arguments, not a scoped instance-priority override."""
    text = text.replace('def Factorial :',
        'local notation "natPower" => (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat _)))\n\ndef Factorial :',1)
    return text.replace('''((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod''', '''(@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val)))) *
  (@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => natPower length.val (profile.multiplicity length.val))))''')


def shared_finiteness_parameters(text):
    """Factor repeated hypotheses; retain all seven named support proofs."""
    for name in ('finitePartitions','finiteFanBlocks','finitePartitionBlock','gammaOrbitFinite',
                 'finiteSomewhereGraphs','finiteTwoRootGraphs','finiteTerminalGraphs'):
        match=re.search(r'(?ms)^instance '+name+r'\b.*?(?=^\S|\Z)',text)
        assert match,name
        text=text[:match.start()]+text[match.end():]
    # This local attribute affected only finiteTerminalGraphs, whose graph
    # population has no cycle-partition argument. The effective attribute
    # before the data models remains unchanged.
    text=text.replace('attribute [local instance] cycle_partition_finite\n\n','',1)
    group='''instance gammaOrbitFinite {V : Type} [Finite V] (action : LabelIso V V) :
    Finite (PermutationOrbit action) := by sorry

variable {V : Type u}
instance finitePartitions [Finite V] : Finite (Setoid V) := by sorry
instance finiteFanBlocks [Finite V] (a b : V) : Finite (AnchoredBlock V a b) := by sorry
instance finitePartitionBlock [Finite V] (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by sorry
instance finiteSomewhereGraphs [Finite V] : Finite (SomewhereStrongGraph V) := by sorry
instance finiteTwoRootGraphs [Finite V] (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry
instance finiteTerminalGraphs [Finite V] (a b : V) :
    Finite {E : V → V → Prop // TwoRootTerminal E a b} := by infer_instance

'''
    closing=text.index('end ReducibleFlow.Statement\n')
    text=text[:closing]+group+text[closing:]
    # The outer public/noncomputable scope already covers both namespaces.
    text=text.replace('''@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace ReducibleFlow.Statement''','namespace ReducibleFlow.Statement',1)
    text=text.replace('noncomputable section\n\nuniverse','noncomputable section\nuniverse',1)
    text=text.replace('universe u v w z\n\nnamespace','universe u v w z\nnamespace',1)
    return clean(text)


def pin_rational_sums(text):
    """Match each native rational sum; leave nested word-mass sums alone."""
    for name in ('sExp','sProduct','sCompose','cAdd','cExp','sQuotient','sLog',
                 'unrootedUEEOperator','eulerTrace'):
        match=re.search(r'(?ms)^def '+name+r'\b.*?(?=^\S|\Z)',text)
        assert match,name
        body=match[0]
        zero = '(@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring))'
        positions=[m.start() for m in re.finditer(r'\.sum\b',body)
                   if body[m.start()-1:m.start()]==')']
        for finish in reversed(positions):
            depth=0
            for start in range(finish-1,-1,-1):
                if body[start]==')': depth+=1
                elif body[start]=='(':
                    depth-=1
                    if depth==0: break
            assert depth==0,(name,finish)
            body=body[:start]+'(@List.sum Rat _ '+zero+' '+body[start:finish]+')'+body[finish+4:]
        text=text[:match.start()]+body+text[match.end():]
    return text


def main():
    OUT.mkdir(exist_ok=True)
    sources = {}
    root = clean((GS/'rebalanced_companions/RebalancedRootedChallenge.lean').read_text(encoding='utf-8'))
    begin = root.index('theorem unitPoolNumericProfile._proof_2')
    end = root.index('\n', root.index('  outside := unitPoolNumericProfile._proof_2', begin))
    root = root[:begin]+'''def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]
'''+root[end:]
    # State ordinary relation lemmas and use the literal native setoid terms.
    # A whole opaque iseqv proof produced a compiler helper with the same
    # name but a different type from the native component proof. No matcher
    # cache manipulation or auxiliary-name registry target is needed.
    for module,parent,prefix in [('LoopEncoding','rootedFamilySetoid','rooted_iso_'),
                                 ('RootExitIsomorphism','rootExitFamilySetoid','root_exit_iso_')]:
        native=(FORMAL/(module+'.lean')).read_text(encoding='utf-8')
        for suffix in ('refl','symm','trans'):
            name=prefix+suffix
            match=re.search(r'(?ms)^theorem '+name+r'\b(.*?)(?=^\S|\Z)',native)
            assert match,name
            theorem=match[0]
            signature=theorem.split(':=',1)[0].rstrip()
            root=root.replace('def '+parent,signature+' := by sorry\n\n'+'def '+parent,1)
        native_definition=re.search(r'(?ms)^def '+parent+r'\b.*?(?=^\S|\Z)',native)[0]
        source_definition=re.search(r'(?ms)^def '+parent+r'\b.*?(?=^\S|\Z)',root)[0]
        root=root.replace(source_definition,native_definition+'\n',1)
    begin = root.index('structure RootedEnumerationSpecification : Prop where')
    normal = root[root.index('  normalForm : ', begin):root.index('\ntheorem rooted_normal_form_package', begin)]
    normal = normal.removeprefix('  normalForm : ').strip()
    declarations = [
        ('rooted_identities', 'IdentitySpecification', 'rooted_enumeration_package.identities'),
        ('rooted_labeled_counts', 'RootedLabeledSpecification', 'rooted_enumeration_package.labeled.1'),
        ('rooted_exit_counts', '∃ T F, RootedSinkSpecification programmedReach T ∧ RootedExitSpecification programmedReach F',
         'rooted_enumeration_package.labeled.2'),
        ('rooted_unlabeled_counts', 'RootedInventorySpecification', 'rooted_enumeration_package.equivariant'),
        ('rooted_normal_form', normal, 'rooted_normal_form_package.normalForm')]
    unit_spec = '''
def UnitProfileOutput (candidate : NumericCycleProfile) : Prop :=
  candidate.bound = 1 ∧ candidate.multiplicity = singletonOrbitInventory 1

theorem unit_profile_native : UnitProfileOutput unitPoolNumericProfile := by sorry

theorem unit_profile_unique (candidate : NumericCycleProfile)
    (specified : UnitProfileOutput candidate) : candidate = unitPoolNumericProfile := by sorry

abbrev AnchorSelectionProgram := (profile : NumericCycleProfile) → (length : Nat) →
  0 < profile.multiplicity length → NumericCycleSelectionVector profile

def AnchorSelectionOutput (candidate : AnchorSelectionProgram) : Prop :=
  ∀ profile length present index, (candidate profile length present index).val =
    if length = index.val then 1 else 0

theorem anchor_selection_native : AnchorSelectionOutput numericCycleAnchorSelection := by sorry

theorem anchor_selection_unique (candidate : AnchorSelectionProgram)
    (specified : AnchorSelectionOutput candidate) : candidate = numericCycleAnchorSelection := by sorry
'''
    root = root[:begin]+'\n\n'.join('theorem '+name+' : '+typ+' := by sorry'
        for name,typ,_ in declarations)+'\n\nend ReducibleFlow.Statement\n'
    # Pin this sum's ordinary literal-zero argument explicitly. No global or
    # local instance priority changes are needed to reproduce the native term.
    root = root.replace(
        '((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum',
        '@List.sum Nat _ (@Zero.ofOfNat0 Nat _)\n    ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val))')
    root = root.replace('def Factorial :', '''local notation "natPower" => (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat _)))
local notation "intPower" => (@HPow.hPow Int Nat Int (@instHPow Int Nat (@instPowNat Int _)))

def Factorial :''',1)
    root = root.replace('(-1 : Int) ^ n','intPower (-1 : Int) n')
    root = root.replace('(length + 1) ^ (numericCycleProfileCycleCount profile - 1)',
        'natPower (length + 1) (numericCycleProfileCycleCount profile - 1)')
    root = root.replace('''(2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity : Nat)''', '''(natPower 2 (OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity) : Nat)''')
    root = root.replace('''((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod''', '''(@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val)))) *
  (@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => natPower length.val (profile.multiplicity length.val))))''')
    root = root.replace('''((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int))).prod''', '''@List.prod Int _ (@One.ofOfNat1 Int _) ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int)))''')
    for term in ('(finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)',
                 '(finListing n).elements.map (fun i => weight i.val)'):
        root = root.replace('('+term+').sum','@List.sum Nat _ (@Zero.ofOfNat0 Nat _) ('+term+')')
    root,profile_native = profile_contracts(root)
    sources['rooted_challenge'] = write('RefereeRootedChallenge.lean', root)
    solution = 'module\npublic import RebalancedCompanionPackages\n\n@[expose] public section\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n'
    solution += '\n\n'.join('theorem '+name+' : '+typ+' := by\n  exact '+proof for name,typ,proof in declarations)
    unit_native = unit_spec.replace(':= by sorry', ':= ⟨rfl, rfl⟩', 1).replace(
        ':= by sorry', ''' := by
  cases candidate with
  | mk bound multiplicity zero outside =>
    rcases specified with ⟨rfl, rfl⟩
    rfl''', 1)
    unit_native = unit_native.replace(':= by sorry', ''' := by
  intro profile length present index
  dsimp [numericCycleAnchorSelection]
  split <;> rfl''', 1).replace(':= by sorry', ''' := by
  funext profile length present index
  apply Fin.ext
  exact (specified profile length present index).trans
    (anchor_selection_native profile length present index).symm''', 1)
    solution += '\n'+unit_native
    solution += '\n'+profile_native
    solution += '\n\n'+'\n'.join('#print axioms '+name for name,_,_ in declarations)+'\nend ReducibleFlow.Statement\n'
    sources['rooted_solution'] = write('RefereeRootedSolution.lean', solution)

    arithmetic = clean((GS/'arithmetic_theory/PublicationArithmeticChallenge.lean').read_text(encoding='utf-8'))
    start = arithmetic.index('structure PublicationArithmetic where')
    end = arithmetic.index('\nstructure ArithmeticCarrierSpecification', start)
    record = arithmetic[start:arithmetic.index('\ndef publicationArithmetic', start)]
    _, members = fields(record)
    members = [(name, typ) for name,typ in members if name != 'arithmeticPrefix']
    assert len(members) == 40
    # Boundary/shape consequences are not original paper theorem rows. Their
    # native proofs and named Solution wrappers stay in verified support.
    support_only = {'claim_massKernel_above','claim_massKernel_singleton',
        'claim_gamma_partition_word_length','claim_gamma_partition_word_strictly_shorter',
        'claim_gamma_empty_census','claim_gamma_singleton_census'}
    header = 'def arithmeticData : PublicationArithmeticData6 := by sorry\n\n'
    header += 'theorem arithmetic_data_unique (candidate : PublicationArithmeticData6) :\n  candidate = arithmeticData := by sorry\n\n'
    challenge_theorems, solution_theorems = [], []
    for field, typ in members:
        typ = re.sub(r'(?<![\w.])arithmeticPrefix', 'arithmeticData', typ)
        typ = typ.replace('(fun v => if v=p then 1 else 0)',
            '(fun v => @ite Nat (v=p) (Classical.propDecidable (v=p)) 1 0)')
        if field not in support_only:
            challenge_theorems.append('theorem '+named(field)+' : '+typ+' := by sorry')
        solution_theorems.append('theorem '+named(field)+' : '+typ+' := by\n  exact publicationArithmetic.'+field)
    aliases, readable_solutions = readable_theorems(solution_theorems)
    arithmetic = arithmetic[:start]+header+'\n\n'.join(challenge_theorems)+'\n'+arithmetic[end:]
    arithmetic = determined_records(arithmetic)
    # Preserve the native alias kinds and named finiteness witnesses. Replacing
    # regular definitions by abbreviations changes literal subtype-predicate
    # arguments even though the kernel proves the resulting types equivalent.
    arithmetic = arithmetic.replace('n ≤ values.sum',
        'n ≤ @List.sum Nat _ (@Zero.ofOfNat0 Nat _) values')
    arithmetic = arithmetic.replace('bound := word.sum',
        'bound := @List.sum Nat _ (@Zero.ofOfNat0 Nat _) word',1)
    # A direct reference to Mathlib's factorial emits no fresh match helper.
    # Its full-function equation is a separate compared theorem, not a hole.
    arithmetic = arithmetic.replace('''def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n''', 'def Factorial : Nat → Nat := Nat.factorial')
    arithmetic = arithmetic.replace(
        '((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum',
        '@List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val))')
    arithmetic = arithmetic.replace('theorem arithmetic_data_unique',
        'theorem factorial_program : Factorial = Nat.factorial := by sorry\n\ntheorem arithmetic_data_unique',1)
    arithmetic = arithmetic.replace('''  match mode with
  | .some => SomeElectionReducible E
  | .every => EveryElectionReducible E''',
        '  ElectionMode.casesOn (motive := fun _ => Prop) mode (SomeElectionReducible E) (EveryElectionReducible E)',1)
    arithmetic = arithmetic.replace('theorem factorial_program', '''theorem election_mode_program {V : Type u} (E : V → V → Prop) :
  ElectionModeValid .some E = SomeElectionReducible E ∧ ElectionModeValid .every E = EveryElectionReducible E := by sorry

theorem factorial_program''',1)
    arithmetic = arithmetic.replace('''  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }''',
        '  exact ⟨(fun v => v + 1), (fun v => v - 1), by sorry, by sorry⟩',1)
    arithmetic = arithmetic.replace('theorem election_mode_program', '''theorem cyclic_permutation_program (size : Nat) [NeZero size] (positive : 0 < size) :
  (cyclicPermutation size positive).forward = (fun v => v + 1) ∧
  (cyclicPermutation size positive).backward = (fun v => v - 1) := by sorry

theorem election_mode_program''',1)
    arithmetic, removed = prune_unused(arithmetic,
        {named(field) for field,_ in members if field not in support_only} |
        {'arithmeticData','arithmetic_data_unique','arithmetic_carrier_package','factorial_program','election_mode_program','cyclic_permutation_program',
         'finitePartitions','finiteFanBlocks','finitePartitionBlock','gammaOrbitFinite',
         'finiteSomewhereGraphs','finiteTwoRootGraphs','finiteTerminalGraphs'})
    arithmetic=shared_finiteness_parameters(arithmetic)
    for original, readable in zip(solution_theorems, readable_solutions):
        source = original.rsplit(' := by', 1)[0]+' := by sorry'
        if source in arithmetic:
            arithmetic = arithmetic.replace(source, readable.rsplit(' := by', 1)[0]+' := by sorry')
    arithmetic = arithmetic.replace('theorem publication_', aliases+'theorem publication_', 1)
    solution_theorems = readable_solutions
    sources['arithmetic_challenge'] = write('RefereeArithmeticChallenge.lean', arithmetic)
    solution = '''module
public import PublicationArithmeticCertificate
public import ArithmeticCarrierPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
def arithmeticData : PublicationArithmeticData6 := nativePublicationArithmeticData6
theorem arithmetic_data_unique (candidate : PublicationArithmeticData6) :
    candidate = arithmeticData := arithmetic_data_6_unique candidate

theorem factorial_program : Factorial = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [Factorial, Nat.factorial_succ, ih]

def FactorialProgramOutput (candidate : Nat → Nat) : Prop := candidate = Nat.factorial

theorem factorial_program_output_native : FactorialProgramOutput Factorial := factorial_program

theorem factorial_program_output_unique (candidate : Nat → Nat)
    (specified : FactorialProgramOutput candidate) : candidate = Factorial :=
  specified.trans factorial_program.symm

theorem election_mode_program {V : Type u} (E : V → V → Prop) :
    ElectionModeValid .some E = SomeElectionReducible E ∧ ElectionModeValid .every E = EveryElectionReducible E := ⟨rfl, rfl⟩

def ModeSelectorOutput (candidate : {V : Type u} → ElectionMode → (V → V → Prop) → Prop) : Prop :=
  ∀ (V : Type u) (E : V → V → Prop),
    candidate .some E = SomeElectionReducible E ∧ candidate .every E = EveryElectionReducible E

theorem mode_selector_output_native : ModeSelectorOutput (@ElectionModeValid.{u}) := by
  intro V E
  exact ⟨rfl, rfl⟩

theorem mode_selector_output_unique
    (candidate : {V : Type u} → ElectionMode → (V → V → Prop) → Prop)
    (specified : ModeSelectorOutput @candidate) : @candidate = @ElectionModeValid.{u} := by
  funext V mode E
  cases mode with
  | some => exact (specified V E).1
  | every => exact (specified V E).2

theorem cyclic_permutation_program (size : Nat) [NeZero size] (positive : 0 < size) :
    (cyclicPermutation size positive).forward = (fun v => v + 1) ∧
    (cyclicPermutation size positive).backward = (fun v => v - 1) := ⟨rfl, rfl⟩

def CyclicPermutationOutput
    (candidate : (size : Nat) → 0 < size → LabelIso (Fin size) (Fin size)) : Prop :=
  ∀ (size : Nat) [NeZero size] (positive : 0 < size),
    (candidate size positive).forward = (fun v => v + 1) ∧
    (candidate size positive).backward = (fun v => v - 1)

theorem label_iso_fields_unique {V : Type u} {first second : LabelIso V V}
    (forward : first.forward = second.forward) (backward : first.backward = second.backward) : first = second := by
  cases first
  cases second
  cases forward
  cases backward
  rfl

theorem cyclic_permutation_output_native : CyclicPermutationOutput cyclicPermutation := cyclic_permutation_program

theorem cyclic_permutation_output_unique
    (candidate : (size : Nat) → 0 < size → LabelIso (Fin size) (Fin size))
    (specified : CyclicPermutationOutput candidate) : candidate = cyclicPermutation := by
  funext size positive
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  apply label_iso_fields_unique
  · exact (specified size positive).1.trans (cyclic_permutation_program size positive).1.symm
  · exact (specified size positive).2.trans (cyclic_permutation_program size positive).2.symm
'''
    solution += DETERMINED+aliases+'\n\n'.join(solution_theorems)+'\n\n'
    solution += '\n'.join('#print axioms '+named(field) for field,_ in members)+'\nend ReducibleFlow.Statement\n'
    sources['arithmetic_solution'] = write('RefereeArithmeticSolution.lean', solution)

    structure = clean((GS/'rebalanced_companions/RebalancedStructureChallenge.lean').read_text(encoding='utf-8'))
    structure = pin_centralizer_instances(structure)
    structure = pin_rational_sums(structure)
    structure = structure.replace('''def sPower (f : RationalSeries) : Nat → RationalSeries
  | 0 => sOne
  | k+1 => sProduct (sPower f k) f''',
        'def sPower (f : RationalSeries) : Nat → RationalSeries := Nat.rec sOne (fun _ previous => sProduct previous f)')
    structure = structure.replace('((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum',
        '@List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0))')
    structure = structure.replace(
        '((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum',
        '@List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val))')
    structure = structure.replace('(table.map (fun entry => entry.snd*observe entry.fst)).sum',
        '@List.sum Rat _ (@Zero.ofOfNat0 Rat _) (table.map (fun entry => entry.snd*observe entry.fst))')
    dag = (GS/'DagCoverageModels.lean').read_text(encoding='utf-8')
    targets = dag[dag.index('def coverageTargets'):dag.index('/-- Literal DAG populations')]
    formula = dag[dag.index('def flatStrongFormula'):dag.index('/-- Both coverage sieves')]
    position = structure.index('def FlatStrongNumberOutput')
    structure = structure[:position]+'open scoped BigOperators\n\n'+targets+formula+structure[position:]
    structure = structure.replace('def flatStrongNumber (n : Nat) : Nat := by sorry',
        'def flatStrongNumber (n : Nat) : Nat := (flatStrongFormula n).toNat')
    # Referee's explicit alternative: the older self-core DP remains fully
    # proved supporting material, not an extra count-only registry claim.
    # This is not one of the 74 original theorem rows; all 74 and all 37
    # exact-family certificates remain in the retained native library.
    start = structure.index('def SelfcoreGraph')
    end = structure.index('open scoped BigOperators',start)
    structure = structure[:start]+structure[end:]
    start = structure.index('structure PublicationStructureSpecification : Prop where')
    finish = structure.index('structure StructuralDataSpecification',start)
    record = structure[start:structure.index('\ntheorem publication_structure_package',start)]
    _,structure_fields = fields(record)
    structure_names = ['every_root_geometry','single_entry_and_reversal','sharp_edge_bound',
        'every_root_species','unique_entry_species','support_structure',
        'rooted_cycle_index','unpointed_cycle_index']
    assert len(structure_fields)==len(structure_names)==8
    structure = structure[:start]+'\n\n'.join('theorem '+name+' : '+typ+' := by sorry'
        for name,(_,typ) in zip(structure_names,structure_fields))+'\n\n'+structure[finish:]
    structure = structure.replace('\nend ReducibleFlow.Statement\n', '''
theorem flat_strong_program : ∀ n, flatStrongNumber n = (flatStrongFormula n).toNat := by sorry

end ReducibleFlow.Statement
''')
    structure = structure.replace('\nend ReducibleFlow.Statement\n',
        '\n'+series_contract()+' := by sorry\n\nend ReducibleFlow.Statement\n')
    sources['structure_challenge'] = write('RefereeStructureChallenge.lean', structure)
    solution = 'module\npublic import RebalancedCompanionPackages\npublic import FlatStrongFamilyPackages\n\n'
    solution += '@[expose] public section\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n'
    solution += '\n\n'.join('theorem '+name+' : '+typ+' := by\n  exact publication_structure_package.'+field
        for name,(field,typ) in zip(structure_names,structure_fields))+'\n\n'
    solution += '''theorem flat_strong_program : ∀ n, flatStrongNumber n = (flatStrongFormula n).toNat := by
  intro n
  rfl

def FlatStrongProgramOutput (candidate : Nat → Nat) : Prop :=
  ∀ n, candidate n = (flatStrongFormula n).toNat

theorem flat_strong_program_output_native : FlatStrongProgramOutput flatStrongNumber := flat_strong_program

theorem flat_strong_program_output_unique (candidate : Nat → Nat)
    (specified : FlatStrongProgramOutput candidate) : candidate = flatStrongNumber := by
  funext n
  exact (specified n).trans (flat_strong_program n).symm

'''
    solution += series_native()
    solution += '\n'.join('#print axioms '+name for name in structure_names)+'\nend ReducibleFlow.Statement\n'
    sources['structure_solution'] = write('RefereeStructureSolution.lean',solution)
    report = dict(status='CANDIDATES_ONLY_NOT_VERIFIED', sources=sources,
        fresh_Lean_or_Comparator_pass=False, registry_ready=False,
        open=['Fresh isolated compiler/type/axiom checks for every changed entry',
              'Independent semantic review and source-bound official Comparator/NanoDa',
              'Final size/common-base review and fresh pinned layout build'],
        named_arithmetic_claims=[named(field) for field,_ in members if field not in support_only],
        named_structure_claims=structure_names,
        named_boundary_shape_support=[named(field) for field,_ in members if field in support_only],
        unused_arithmetic_Challenge_scaffolding_removed=removed,
        extra_selfcore_implementation_certificate='Retained as fully proved support under the referee alternative; no count-only placeholder registered.',
        original_74_rows_or_37_exact_family_certificates_removed=False,
        existing_proof_library_or_receipts_modified=False)
    (OUT/'CANDIDATE_STATUS.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
