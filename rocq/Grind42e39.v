Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 133). *)
Lemma NUM74X698 : 726254230 = S 726254229.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
