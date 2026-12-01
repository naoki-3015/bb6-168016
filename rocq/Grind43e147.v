Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 230). *)
Lemma NUM75X733 : 637309044 = 2 * 283782430 + 69744184.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
