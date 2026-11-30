Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 71). *)
Lemma NUM71X133 : 50714652 = 2 * 25357324 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
