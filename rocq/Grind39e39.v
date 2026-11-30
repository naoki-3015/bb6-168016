Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 44). *)
Lemma NUM71X145 : 420067288 = 2 * 210033642 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
