Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 244). *)
Lemma NUM74X778 : 61834215 = S 61834214.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
