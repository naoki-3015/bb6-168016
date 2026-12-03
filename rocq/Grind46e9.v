Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1005). *)
Lemma NUM78X2011 : 60832968 = 60832969 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
