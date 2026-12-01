Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 256). *)
Lemma NUM74X183 : 55522236 = 2 * 27761116 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
