Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 56). *)
Lemma NUM71X86 : 170533572 = S 170533571.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
