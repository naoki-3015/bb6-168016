Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 804). *)
Lemma NUM78X4501 : 169529774 = 2 * 51762730 + 66004314.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
