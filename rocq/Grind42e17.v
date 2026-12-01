Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 113). *)
Lemma NUM74X587 : 1205050680 = 1205050682 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
