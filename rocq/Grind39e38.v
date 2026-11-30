Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 43). *)
Lemma NUM71X143 : 420067288 = 420067289 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
