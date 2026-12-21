import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-475,-951,7,11⟩,0xd9f7ffefcf9ffffff9f,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 2045232542
def period : Nat := 188

def a0 : Packed := ⟨(-469,-943),.south,0xe0700000000000b0804020000070607070300000606050503000000060504020000000005030100000000050301000004030305020000000101020200000000000000000000000000000000⟩
def a64 : Packed := ⟨(-473,-947),.south,0xf0800020200000e0c06050200090a0d0c0400000709090804000000070604040200000005040402000000050402000004030305020000000101020200000000000000000000000000000000⟩
def a128 : Packed := ⟨(-475,-945),.south,0xf0800020200000e0c07060200090a0d0e0600000709090a06010100070705050300000006050402000000060503010005060505030100030705040502000203030202020000000000000000⟩
def a188 : Packed := ⟨(-471,-945),.south,0xf0800020200000e0c07060200090a0d0e07010007090a0b08040200070706070703000006060505030000060605040205060506050301030706050503010203040303050200000001010202⟩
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
end TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRRLLRRR.blank_if_entry
