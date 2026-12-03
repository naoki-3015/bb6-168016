Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 473). *)
Lemma NUM78X3360 : 975036721 = S 975036720.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
