import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLRRRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1652,2869,8,15⟩,0x3f7f7f7f7fffffffff3f1f1f3e3818,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 74811783809
def period : Nat := 304

def a0 : Packed := ⟨(1655,2870),.east,0x102020101000000040606040100000008090804010000090b0b08040100000e000d070401000003050d0502010000030f0a0602010000000006060401000000000006040100000000000604010000000007040301000000000602000000000000000100000000⟩
def a64 : Packed := ⟨(1657,2874),.east,0x1020201010000000406060401000000090a08040100000a0c0c09040100000f010d080602000004070e070502000004100c0a050200000000070a0702000000000008060100000000000705010000000008070501000000000705030000000000000201000000⟩
def a128 : Packed := ⟨(1657,2878),.east,0x101010101010000020405050401000004070909050100000a0c0a060301000a0d100d040100000f01100b0602000004080f070502000004110d0a050200000000080a0702000000000008060100000000000705010000000008070501000000000705030000000000000201000000⟩
def a192 : Packed := ⟨(1655,2878),.west,0x101010101010000020405050401000004070909060200000b0e0c090602000b0e1312080401001002130f08040100040911080604010004110d0a060401000000080a0804010000000008060201000000000705010000000008070501000000000705030000000000000201000000⟩
def a256 : Packed := ⟨(1655,2882),.west,0x10102020101000102040506040100030608080704010005090b0a070401000b0e0e0b0704010b0e13130a0402011002130f08040100040911080604010004110d0a060401000000080a0804010000000008060201000000000705010000000008070501000000000705030000000000000201000000⟩
def a304 : Packed := ⟨(1653,2872),.east,0x10102020101000102040606040100030608090804010005090b0b080401000b0e100d0704010b0e13150d0502011002130f0a060201040911080606040104110d0a060604010000080a0806040100000008070403010000000706020001000008070501000000000705030000000000000201000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a304 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a304 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a304 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLRRRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRRRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRRRLRLRR.blank_if_entry
