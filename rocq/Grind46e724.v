Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 667). *)
Lemma NUM78X3141 : 295430930 = 2 * 147715461 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
