Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s13728 : 4429583327 <= 4457656795.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75s10756 : 16822171 <= 16948628.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
