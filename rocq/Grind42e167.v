Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 249). *)
Lemma NUM74X652 : 56853263 = S 56853262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
