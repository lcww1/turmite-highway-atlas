import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1077,-509,10,11⟩,0x1c0380fe7fbffffdff7fc7f1fc1f,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 6544837734
def period : Nat := 336

def a0 : Packed := ⟨(-1069,-499),.south,0x902080000000000000000030c090000000000000008010c050100000000070a050c0502010000080b01050e08050100000303080b0c09040100000000030407090401000000000002030505010000000000000101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1069,-503),.north,0xa04090000000000000000050f0a000000000000000b060f060100000000090e090f06020100000a0e03081109050100000505090e0f0a040100000000030508090401000000000002030505010000000000000101010100000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1073,-505),.south,0xa04090000000000000000050f0a000000000000000b0710060100000000090f0b1109050200000a0f060b150e0802000005050c13140e05010000000105080a0a0501000000010102030505010000000000000101010100000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-1069,-505),.north,0xa04090000000000000000050f0a000000000000000b0710060100000000090f0b110a060200000a0f060b16100902000005050c13151007020000000207090b0e090301000003030305080a050100000000000203050501000000000000010101010000000000000000000000⟩
def a256 : Packed := ⟨(-1073,-505),.north,0xa04090000000000000000050f0a000000000000000b0710060100000000090f0b110a070300000a0f060c17110b03000005050d1619140a0300000003080b10130b04020000030303080b0a060200000000000304060803000000000000020203030000000000000000000000⟩
def a320 : Packed := ⟨(-1073,-501),.north,0xa04090000000000000000050f0a000000000000000b0710070201010000090f0b120c090501000a0f060d18110c05010005050d171a150c0502010003080b11150e08050100030303080b0c090401000000000304070904010000000000020305050100000000000001010101⟩
def a336 : Packed := ⟨(-1071,-501),.south,0xa050a000000000000000007120b000000000000000c0912080201010000090f0c130c090501000a0f060d18110c05010005050d171a150c0502010003080b11150e08050100030303080b0c090401000000000304070904010000000000020305050100000000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a336 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a336 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a336 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLLLL.blank_if_entry
