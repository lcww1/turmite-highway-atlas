import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-508,434,10,8⟩,0xfffff7fdfffffdf67c0f,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 330608977
def period : Nat := 212

def a0 : Packed := ⟨(-499,436),.west,0x10202010102020000000304040303050200000b0605050505040200000f0806060005040200000008060000050402000000000000000005030000⟩
def a64 : Packed := ⟨(-507,440),.west,0x202020201010100000005070404030303000000090a040404050200000d0c0905050504020000110b08060005040200000009070000050402000000000000000005030000⟩
def a128 : Packed := ⟨(-507,440),.east,0x2020101020201010101020503030404030303010006080404040405020000090b050505050301000d0c0906060605030100110b08060006050301000009070000060503010000000000000006040000⟩
def a192 : Packed := ⟨(-501,438),.east,0x2020101020201010202020503030404030305020006090605050505040200090c070606060504020d0c0906060606050402110b08060006060505030009070000060506070300000000000006050302⟩
def a212 : Packed := ⟨(-501,438),.west,0x20201010202010102020206040304040303050200080b06050505050402000b0f080606060504020d0d0c08060606050402110b09070006060505030009070000060506070300000000000006050302⟩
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
end TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLRR.blank_if_entry
