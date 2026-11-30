Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 247). *)
Lemma NUM72X687 : 53354089 = 2 * 7868201 + 37617687.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
