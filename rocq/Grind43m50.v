Require Import Arith Lia.
Require Import Grind43h.
Lemma P75u15888 : 1 <= 211090328.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
