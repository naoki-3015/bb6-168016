Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 100). *)
Lemma NUM69X282 : 156233211 = 2 * 41106487 + 74020237.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
