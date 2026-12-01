Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 238). *)
Lemma NUM74X304 : 69446092 = S 69446091.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
