Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s2883 : 10833036214 + 1 <= 11637616592.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75s2297 : 18615207 <= 22662370.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
