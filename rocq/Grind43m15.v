Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s18373 : 8859166659 <= 10183002230.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75u4724 : 1 <= 20952159.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
