Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1071). *)
Lemma NUM78X1146 : 47236176 = 47236177 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
