Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 111). *)
Lemma NUM74X581 : 1205050686 = S 1205050685.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
