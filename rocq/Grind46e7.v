Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1003). *)
Lemma NUM78X1086 : 61234067 = 61234069 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
