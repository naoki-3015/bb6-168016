Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 243). *)
Lemma NUM74X776 : 61834215 = S 61834214.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
