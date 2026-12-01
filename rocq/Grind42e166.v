Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 248). *)
Lemma NUM74X650 : 56853263 = S 56853262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
