Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 180). *)
Lemma NUM74X189 : 193545167 = 2 * 55522236 + 82500695.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
