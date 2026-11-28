Require Import Arith Lia.
Require Import Grind32h.
Lemma P64s2207 : 130856034 <= 142303471.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P64s2199 : 17040398 <= 17692505.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
