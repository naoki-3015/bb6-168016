Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 257). *)
Lemma NUM74X185 : 55522236 = S 55522235.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
