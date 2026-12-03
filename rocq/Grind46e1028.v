Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 940). *)
Lemma NUM78X2929 : 80027080 = S 80027079.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
