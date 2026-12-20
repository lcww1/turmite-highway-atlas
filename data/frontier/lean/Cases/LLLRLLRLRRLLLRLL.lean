import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRRLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-622,304,10,12⟩,0x1fc7fffdff3fcfffffff7fdfffff7f,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 457160210
def period : Nat := 380

def a0 : Packed := ⟨(-613,313),.south,0x9090a050000000000000c080905000000060c000e0905060300000006080d0c0705030000000005070c0b0501000000000b05070a060100000a0a0e090204070300000a07080a05010303000000040406080300000000000002020303000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-619,309),.south,0xa0b0b050000000000000e0a0a06030300070d01100a05070703000007090f0e0705060300000005080d0b0504030000000b05070b090401000a0a0e090205090501000a07080a05010303000000040406080300000000000002020303000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-615,309),.north,0xa0b0b050000000000000e0a0a06030300070d01100a05070703000007090f0e0705060300000005080d0b0504030000000b05070b090401000a0a0e0a04060a0601000a080a0d080204070300000506080a0501030300000003040608030000000000000202030300000000000000000000000000⟩
def a192 : Packed := ⟨(-621,311),.south,0xa0b0b060103030000000e0a0b07040703070d01100d09090a05000007090f110c08090500000005080d0d0805030000000b05070c0b0501000a0a0f0b05070a0601000a080a0e090204070300000506080a0501030300000003040608030000000000000202030300000000000000000000000000⟩
def a256 : Packed := ⟨(-617,305),.north,0xa0b0b060103030000000e0a0b07040703070d01100d09090a05000007090f110c08090500000005080d0d0805060300000b05070c0b0504030a0a0f0b05070b0904010a080a0e0902050a0601000506080a0501040703000003040608040103030000000203050703000000000000020203030000⟩
def a320 : Packed := ⟨(-613,305),.north,0xa0b0b060103030000000e0a0b07040703070d01100d09090a05000007090f110c08090500000005080d0d0805060300000b05070c0b0504030b0b0f0b05070b0904010b0a0b0e0a04060a0601000708090d080204070300040907080a050103030206050404060803000003030000020203030000⟩
def a380 : Packed := ⟨(-615,311),.south,0xa0b0b06010303000000110d0b07040703070d01141109090a050000070a13140c080905000000060c100e0905060300000c06080d0c0705030b0b0f0b05070c0b05010b0b0c0f0b05070a060100080a0a0e090204070300050a07080a050103030307050404060803000003030000020203030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a380 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a380 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a380 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRRLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRLLLRLL.blank_if_entry
