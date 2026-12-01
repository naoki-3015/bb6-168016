Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 173). *)
Lemma NUM74X973 : 243950854 = S 243950853.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
