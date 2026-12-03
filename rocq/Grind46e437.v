Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 408). *)
Lemma NUM78X72 : 1509873966 = S 1509873965.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
