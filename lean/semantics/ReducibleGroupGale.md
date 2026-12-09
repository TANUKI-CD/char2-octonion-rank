# Opposing rank losses at a reducible pencil

`zorn_pencil_opposing_kernels_contract_zero` assumes that the two independent orthogonal null inputs have all active labels in the supplied set. An input in the second annihilator of that set lies in the common multiplication kernel of those two inputs. The span of the products with that common kernel is the sum of the two slice images. An input in the third annihilator therefore pairs to zero with every such product.

`zorn_null_pencil_erasure_rank_loss_sum` treats one exceptional group $A$ of the twelve local labels $L$. The two-space has support exactly $L$ with $A$ removed. The hypotheses on the regular slice force full opposing rank on $L$. It follows that evaluation on $A$ injects each opposing kernel into the $A$ coordinate space. The evaluations at the supplied first input are the nonzero diagonal weights of the contraction on this space. Incorporating them into the third evaluation gives two orthogonal images, so their dimensions sum to at most the number of labels in $A$. At a generic null slice of the two-space Sylvester's inequality gives the reverse inequality. The dimensions in the result are those of the kernels on the actual retained labels.

[Written proof](../../proofs/reducible_six_circuit.pdf)
