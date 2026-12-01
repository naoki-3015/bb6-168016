Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 348). *)
Lemma NUM75X736 : 141912435 = 2 * 63758 + 141784919.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
