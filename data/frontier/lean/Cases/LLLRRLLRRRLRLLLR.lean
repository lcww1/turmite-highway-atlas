import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-365,-43,8,8⟩,0xffffffffffff3e20,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(0,2)⟩
def clock : Nat := 250157155
def period : Nat := 172

def a0 : Packed := ⟨(-360,-43),.east,0x1010101000000020306060201000103090b0a07010001060e020e08030000000004010a05000000000000000000⟩
def a64 : Packed := ⟨(-362,-41),.west,0x1010101000000010205050201000001060a0b0702010002080f0e0b070100020810050f08030000000106020a05000000010000000000⟩
def a128 : Packed := ⟨(-360,-39),.east,0x1010303010100010207090705010001060d110c060200020810120f09030102081005110a050100000106020b06000000010000000000⟩
def a172 : Packed := ⟨(-360,-41),.east,0x1010101000000020306060201000103090b0a07010001060e120e08030002081014110a050202081006120b060200000106020b06000000010000000000⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRRRLRLLLR.blank_if_entry
