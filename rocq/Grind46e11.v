Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1007). *)
Lemma NUM78X2015 : 60832968 = S 60832967.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
