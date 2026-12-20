import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨244,-256,8,8⟩,0x60f1f7ffffefefc,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 100393112
def period : Nat := 172

def a0 : Packed := ⟨(244,-250),.south,0x40b000000000003070c000000000205090c000000010407090b090000010406060503000001010202010000000000000000000000000000000000⟩
def a64 : Packed := ⟨(246,-254),.south,0x50c0000000000040a0f0100000003060b100200010205080a0e0b0001040709090603000104050504020000010101010101000000000000000000⟩
def a128 : Packed := ⟨(250,-254),.north,0x50c0000000000050c1001000000040a0f1102000103060b10120c000105080a0e0b04000206060606030001040402010101000101010100000000⟩
def a172 : Packed := ⟨(246,-252),.south,0x50c0000000000050c1001000000040b101102000103070c10120c010205090c100c04010407090b09040001040606050301000101020201010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a172 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a172 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a172 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL.blank_if_entry
