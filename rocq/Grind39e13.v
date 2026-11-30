Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 20). *)
Lemma NUM71X8 : 3052983438 = 2 * 1181183949 + 690615540.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
