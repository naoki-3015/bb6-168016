Require Import Arith Lia.
Require Import Grind43h.
Lemma P75u251 : 1 <= 148968828.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
