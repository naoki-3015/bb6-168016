Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 138). *)
Lemma NUM74X307 : 601326154 = 2 * 69446091 + 462433972.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
