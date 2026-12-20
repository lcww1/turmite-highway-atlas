import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨386,-17,9,10⟩,0x10f8fc7fbffffffffffdfe,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 181685801
def period : Nat := 180

def a0 : Packed := ⟨(389,-8),.east,0x5000000000001030304000000000000010408000000000000010408090900000001040404090703000001040302040503000000010302000103000000000101000001000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(393,-14),.east,0x60000000001030505050000000001020407090000000000000307090909000000010607070b0703000104060505060603000103020403010203000000000103020001000000000001010000000000000000000000⟩
def a128 : Packed := ⟨(391,-10),.east,0x600000000010305060600000000010204090a00000000000003080a0a0a000000010607080d0904000104060606080904010404020605020404010403010204030102000103020001030200000001010000010100⟩
def a180 : Packed := ⟨(391,-10),.east,0x6000000000104060606000000010303050a0a00000001030304090b0a0a0000010408090b0e09040001040809090a0904010404040907030404010403020405030102000103020001030200000001010000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRRR
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRRR.blank_if_entry
