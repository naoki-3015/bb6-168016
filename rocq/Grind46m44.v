Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s21880 : 5149318242 <= 6426684941.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78u3846 : 1 <= 19674879.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
