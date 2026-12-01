Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 100). *)
Lemma NUM74X985 : 1522816572 = S 1522816571.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
