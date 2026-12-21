import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLRRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2577,-1490,9,9⟩,0xf8fc7fbffffffffffdfe,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 7804053228
def period : Nat := 188

def a0 : Packed := ⟨(-2574,-1482),.south,0x1030304000000000000010408000000000000010408090900000001040404090703000001040302040503000000010302000103000000000101000001000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-2570,-1488),.south,0x1030505050000000001020407090000000000000307090909000000010607070b0703000104060505060603000203020403010203000000000103020001000000000001010000000000000000000000⟩
def a128 : Packed := ⟨(-2574,-1484),.north,0x1030505050000000001020407090000000000000307090c0c000000010607080f0b04000104060606080904010404020605020404010403010204030102000103020001030200000001010000010100⟩
def a188 : Packed := ⟨(-2572,-1484),.south,0x104060606000000010303060a0a00000001030304090b0c0c0000010408090b100b040001040809090a0904010404040907030404010403020405030102000103020001030200000001010000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRLLRRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRLRLR.blank_if_entry
