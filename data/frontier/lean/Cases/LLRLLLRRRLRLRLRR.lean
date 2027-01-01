import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1605,840,15,8⟩,0xfff9fffffffffe6ffc1fc01f001e00,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 10376304687
def period : Nat := 212

def a0 : Packed := ⟨(1610,843),.east,0x20303020202010100000000020200030706020000040400000001040604010509050000000000000001040709060000000000000000000000020609000000000000000000000000010509000000000000000000⟩
def a64 : Packed := ⟨(1614,843),.west,0x202000000000000000000000202000305030302020201010000010406040104080703000004040000010407090501060a06000000000000000206090a06000000000000000000000105090a00000000000000000000000103070a000000000000000000⟩
def a128 : Packed := ⟨(1618,843),.east,0x202000000000000000000000202000305020000000000000000010405030104070403020202010100010306080501060a07030000040400000106090a0602070a060000000000000105090a0b070000000000000000000103070a0a00000000000000000000000103070a000000000000000000⟩
def a192 : Packed := ⟨(1608,847),.west,0x203030200000100000000000202000307060200010203030302010406040105090504030305050502010407090602070b08030000050500000206090b0702070a060000000000000105090a0b070000000000000000000103070a0a00000000000000000000000103070a000000000000000000⟩
def a212 : Packed := ⟨(1612,845),.east,0x203030202020101000000000202000307060203050404030302010406040105090505050505050502010407090602070b08030000050500000206090b0702070a060000000000000105090a0b070000000000000000000103070a0a00000000000000000000000103070a000000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLRLRR.blank_if_entry
