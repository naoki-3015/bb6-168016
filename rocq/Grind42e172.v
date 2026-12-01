Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 253). *)
Lemma NUM74X797 : 55579185 = 55579187 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
