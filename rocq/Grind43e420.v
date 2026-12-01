Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 477). *)
Lemma NUM75X2201 : 63110956 = 2 * 31555475 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
