Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 289). *)
Lemma NUM75X2355 : 282928008 = 2 * 141464002 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
