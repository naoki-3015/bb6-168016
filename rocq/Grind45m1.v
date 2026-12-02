Require Import Arith Lia.
Require Import Grind45h.
Lemma P77s28 : 3882657010231 + 1 <= 3919400028608.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
