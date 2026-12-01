Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 268). *)
Lemma NUM75X1398 : 329971546 = 2 * 164985771 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
