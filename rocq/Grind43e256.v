Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 329). *)
Lemma NUM75X2358 : 156095516 = S 156095515.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
