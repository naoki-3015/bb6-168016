Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 41). *)
Lemma NUM71X90 : 567886013 = 2 * 170533572 + 226818869.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
