Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 42). *)
Lemma NUM71X153 : 420067290 = S 420067289.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
