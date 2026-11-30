Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 54). *)
Lemma NUM71X82 : 170533572 = 170533573 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
