Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 124). *)
Lemma NUM72X377 : 956335052 = 2 * 478167524 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
